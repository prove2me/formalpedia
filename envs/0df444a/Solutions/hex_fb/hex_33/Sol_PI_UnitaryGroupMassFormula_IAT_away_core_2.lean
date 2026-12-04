-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.IAT.away_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:48:27.249567+00:00
-- url     : https://prove2.me/submissions/544624d9-aa0f-47e4-851e-98dead33af7b

import Definitions.hex_6c.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_UpLatLoc0Of
import Definitions.hex_b9.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayLoc
import Definitions.hex_4d.hex_ba.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PClassE
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_b5.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_AwayCore
import Theorems.hex_b8.hex_81.Thm_P2M_PI_UnitaryGroupMassFormula_IAT_inclE_algebraMap__d79cb33c9520
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c6.hex_12.Thm_Formalism_L2_Geo_Def_PC_lg
import Theorems.hex_c5.hex_82.Thm_Formalism_L2_Geo_Def_PC_pr_lat
import Theorems.hex_81.hex_99.Thm_Formalism_L2_Geo_Def_PC_pr_mulVec
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin n → E)) (hΛ : Formalism.L2.GlobalTheoryTheory.Comp.IsLat Λ)
    (g1 g2 : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (v0 : HeightOneSpectrum (𝓞 F))
    (hst : ∀ q, q ≠ v0 → ∀ z ∈ Formalism.L2.Geo.Def.PC.latV q Λ,
      ((bc (prV (E := E) q) (g2⁻¹ * g1) : GL (Fin n) (E ⊗[F] q.adicCompletion F)) :
        Matrix (Fin n) (Fin n) (E ⊗[F] q.adicCompletion F)) *ᵥ z ∈ Formalism.L2.Geo.Def.PC.latV q Λ)
    (N : ℤ) (hN : N ≠ 0)
    (hM : ∀ z ∈ Formalism.L2.Geo.Def.PC.latV v0 Λ,
      (fun i => inclE (F := F) (v0.adicCompletion F) ((N : ℤ) : E) *
        ((((bc (prV (E := E) v0) (g2⁻¹ * g1) : GL (Fin n) (E ⊗[F] v0.adicCompletion F)) :
          Matrix (Fin n) (Fin n) (E ⊗[F] v0.adicCompletion F)) *ᵥ z) i)) ∈ Formalism.L2.Geo.Def.PC.latV v0 Λ)
    (s : 𝓞 F) (hs : v0.valuation F (algebraMap (𝓞 F) F s / (N : F)) ≤ 1)
    (x : Fin n → E) (hx : x ∈ Formalism.UG.CS.globLat g1 Λ) :
    (algebraMap (𝓞 F) (𝓞 E) s) • x ∈ Formalism.UG.CS.globLat g2 Λ := by
  set a : E := algebraMap F E (algebraMap (𝓞 F) F s) with ha
  have hcoe : algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) s) = a := rfl
  have hxs : (fun i => inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (((algebraMap (𝓞 F) (𝓞 E) s) • x) i)) =
      inclE (F := F) (FiniteAdeleRing (𝓞 F) F) a • (fun i => inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (x i)) := by
    funext i
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Algebra.smul_def, hcoe, map_mul]
  set y : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F :=
    ((g1⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ (fun i => inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (x i))
    with hy
  have hyl : y ∈ Formalism.L2.Geo.Def.PC.latA (F := F) Λ := hx
  show ((g2⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ
      (fun i => inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (((algebraMap (𝓞 F) (𝓞 E) s) • x) i)) ∈
    Formalism.L2.Geo.Def.PC.latA (F := F) Λ
  have e2 : ((g2⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ
      (fun i => inclE (F := F) (FiniteAdeleRing (𝓞 F) F) (x i)) =
      ((g2⁻¹ * g1 : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ y := by
    rw [hy, mulVec_mulVec, ← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]
  rw [hxs, Matrix.mulVec_smul, e2]
  apply Formalism.L2.Geo.Def.PC.lg Λ hΛ.2
  intro q
  have hz := Formalism.L2.Geo.Def.PC.pr_lat q Λ y hyl
  have e3 : (fun i => prV (E := E) q ((inclE (F := F) (FiniteAdeleRing (𝓞 F) F) a •
      (((g2⁻¹ * g1 : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ y)) i)) =
      fun i => inclE (F := F) (q.adicCompletion F) a *
        ((((bc (prV (E := E) q) (g2⁻¹ * g1) : GL (Fin n) (E ⊗[F] q.adicCompletion F)) :
          Matrix (Fin n) (Fin n) (E ⊗[F] q.adicCompletion F)) *ᵥ (fun j => prV (E := E) q (y j))) i) := by
    rw [← Formalism.L2.Geo.Def.PC.pr_mulVec]
    funext i
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    rfl
  rw [e3]
  by_cases hq : q = v0
  · subst hq
    have ho : algebraMap F (q.adicCompletion F) (algebraMap (𝓞 F) F s / (N : F)) ∈ q.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Formalism.UG.P.levelaf_valued_algebraMap]
      exact hs
    have hmem : (1 : E) ⊗ₜ[F] algebraMap F (q.adicCompletion F) (algebraMap (𝓞 F) F s / (N : F)) ∈
        tensInt (F := F) (q.adicCompletion F) (intOE E) (q.adicCompletionIntegers F).toSubring :=
      Subring.subset_closure (Or.inr ⟨⟨_, ho⟩, rfl⟩)
    have hNF : ((N : ℤ) : F) ≠ 0 := Int.cast_ne_zero.2 hN
    have hid : inclE (F := F) (q.adicCompletion F) a =
        ((1 : E) ⊗ₜ[F] algebraMap F (q.adicCompletion F) (algebraMap (𝓞 F) F s / (N : F))) *
          inclE (F := F) (q.adicCompletion F) ((N : ℤ) : E) := by
      rw [ha, show ((N : ℤ) : E) = algebraMap F E ((N : ℤ) : F) from (map_intCast _ N).symm,
        inclE_algebraMap', inclE_algebraMap', Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← map_mul,
        div_mul_cancel₀ _ hNF]
    have := Submodule.smul_mem (Formalism.L2.Geo.Def.PC.latV q Λ) (⟨_, hmem⟩ : Formalism.L2.Geo.Def.PC.SV E q) (hM _ hz)
    convert this using 1
    funext i
    rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul, hid, mul_assoc]
  · have hmem : inclE (F := F) (q.adicCompletion F) a ∈
        tensInt (F := F) (q.adicCompletion F) (intOE E) (q.adicCompletionIntegers F).toSubring :=
      Subring.subset_closure (Or.inl ⟨⟨a, ⟨algebraMap (𝓞 F) (𝓞 E) s, hcoe⟩⟩, rfl⟩)
    have := Submodule.smul_mem (Formalism.L2.Geo.Def.PC.latV q Λ) (⟨_, hmem⟩ : Formalism.L2.Geo.Def.PC.SV E q) (hst q hq _ hz)
    convert this using 1
    funext i
    rw [Pi.smul_apply, Subring.smul_def, smul_eq_mul]
end PI.UnitaryGroupMassFormula.IAT
