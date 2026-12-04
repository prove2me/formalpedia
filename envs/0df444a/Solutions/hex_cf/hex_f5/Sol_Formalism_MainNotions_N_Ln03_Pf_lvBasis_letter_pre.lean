-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvBasis_letter_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:53.524165+00:00
-- url     : https://prove2.me/submissions/6e522306-ec44-46db-8387-28feb910243c

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
import Definitions.hex_02.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisCmp
import Theorems.hex_83.hex_a7.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_letE_idem
import Theorems.hex_9d.hex_ec.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_letter_span
import Theorems.hex_4d.hex_cc.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis_cmp_mem___f1450da9ee16
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map
import Theorems.hex_09.hex_16.Thm_Formalism_MainNotions_N_Ln03_Pf_lvBasis_mem_DcrisL
import Theorems.hex_c5.hex_29.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___inj_6c23b65cefb6
import Theorems.hex_1f.hex_3f.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___mul_d50c1f0ca939


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (hspan : Submodule.span LL (Set.range (W.cmp T)) = Dcris PD T.ρ)
    (h3 : ∀ (x : ↥(W.N T)) (k : ℕ) (hk : W.Q ^ k • W.φD T x ∈ W.N T),
      W.cmp T ⟨_, hk⟩ = ((PD.p : LL) ^ k) • φVB PD (LL := LL) (V := T.V) (W.cmp T x))
    (j : ZMod n) {d : T.V ⊗[Qp] B} (hd : d ∈ DcrisL PD T.ρ (W.emb j)) :
    ∃ d' ∈ DcrisL PD T.ρ (W.emb (j - 1)), φVB PD (LL := LL) (V := T.V) d' = d := by
  have hdU : d ∈ (Dcris PD T.ρ).map (φVB PD (LL := LL) (V := T.V)) := by
    refine Submodule.span_le.2 ?_ (lvBasis_letter_span hspan j hd)
    rintro _ ⟨x, rfl⟩
    exact lvBasis_cmp_mem_φ h3 j ((W.N T).smul_mem _ x.2) (lvBasis_letE_idem j _)
  obtain ⟨d', hd'D, rfl⟩ := hdU
  refine ⟨d', (lvBasis_mem_DcrisL PD T.ρ _ d').2 ⟨hd'D, fun c => ?_⟩, rfl⟩
  apply lvBasis_φ_inj PD (LL := LL) (V := T.V)
  rw [← lvBasis_φ_mul, ((lvBasis_mem_DcrisL PD T.ρ _ _).1 hd).2, map_smul]
  congr 1
  rw [← W.emb_σ (j - 1), AlgHom.comp_apply, sub_add_cancel]
end Formalism.MainNotions.N.Ln03.Pf
