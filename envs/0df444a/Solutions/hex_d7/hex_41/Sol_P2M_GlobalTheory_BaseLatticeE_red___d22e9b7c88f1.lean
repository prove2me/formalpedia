-- Prove2me | solution 1 for P2M_GlobalTheory_BaseLatticeE_red___d22e9b7c88f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:29:13.323264+00:00
-- url     : https://prove2.me/submissions/eefb5998-4374-4e3a-9127-d3837c483953

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalApplyComm
import Definitions.hex_3e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EPolyBase
import Theorems.hex_68.hex_0e.Thm_GlobalTheory_BaseLatticeE_X_smul_eq
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_PhiGam_nab_apply_eq
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_PhiGam_vv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseLatticeE
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n₀ : ℕ}
    (W : LocWach PD LL O v n₀) {k : Type} [Field k] [Algebra O k]
variable {W} {l n : ℕ} {R : RingPG k l} {F : DFun R n G} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} {τ : ZMod n → ZMod n₀}
  {γ : W.Gam} (p : Pres W F ι τ γ) (T : LocLat G Qp LL O) (A : Ob k G) (q : ↥T.L.T →ₗ[O] (Fin A.m → k))
  (i : ZMod n)
variable {T A q}
namespace GlobalTheory.BaseLatticeE
theorem _root_.solution (hq : Onto T A q) (ν : Module.End O ↥(W.NΔ T))
    (hν : ∀ y : ↥(W.NΔ T), W.γD T γ y - y = W.π₀ • ((ν y : ↥(W.NΔ T)) : W.DD T)) (y : ↥(W.NΔ T)) :
    red p T A q i (ν y) = nab ((F.D A).γ i) (red p T A q i y) := by
  have hg : W.γD T γ y ∈ DΔ W T := fun δ hδ => by
    rw [← W.γD_mul, mul_comm, W.γD_mul, y.2.2 δ hδ]
  have h1 := p.j_γ T A q hq i ⟨y, y.2.2⟩ ⟨_, hg⟩ rfl
  have h2 := p.j_smul T A q hq i W.π₀ PowerSeries.X ⟨(ν y : ↥(W.NΔ T)), (ν y).2.2⟩
    (⟨_, hg⟩ - ⟨y, y.2.2⟩) (by rw [← vv_eq_coe_X, p.ι_v]; rfl) (hν y)
  rw [map_sub, h1] at h2
  have h3 := X_smul_eq (A := A) 1 (red p T A q i (ν y))
  rw [pow_one, Nat.cast_one, zpow_one] at h3
  rw [nab_apply_eq]
  change _ = (vv k)⁻¹ • (((F.D A).γ i) (p.j T A q i ⟨y, y.2.2⟩) - p.j T A q i ⟨y, y.2.2⟩)
  rw [h2]
  change _ = (vv k)⁻¹ • ((PowerSeries.X : k⟦X⟧) • red p T A q i (ν y))
  rw [h3, smul_smul, inv_mul_cancel₀ (vv_ne_zero k), one_smul]
end GlobalTheory.BaseLatticeE
