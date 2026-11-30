-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MLF.nl_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:11:36.893243+00:00
-- url     : https://prove2.me/submissions/4016ac1a-0923-4cba-aabc-496958638e4b

import Definitions.hex_d6.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfE
import Definitions.hex_65.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_TmulMkLMemInvLOfValAtMemFilC
import Definitions.hex_02.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfF
import Theorems.hex_01.hex_53.Thm_Formalism_MainNotions_N_Ln34_MLF_good_all
import Theorems.hex_ea.hex_67.Thm_Formalism_MainNotions_N_Ln34_MLF_expS_alg_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_N_Ln34_MLE_rep_exists
import Theorems.hex_56.hex_0e.Thm_Formalism_MainNotions_N_Ln34_MLE_rep_smul
import Theorems.hex_e5.hex_11.Thm_Formalism_MainNotions_N_Ln34_MLE_smul_eq_smulLA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop)
    (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
namespace Formalism.MainNotions.N.Ln34.MLF
theorem _root_.solution (hwd : WD W T Pt π' c) (hp : algebraMap O LL ((PD.p : ℕ) : O) ≠ 0)
    {x : LA W T π' c} (hx : x ∈ LamLA W T π' Eπ h' c ⊤) (k : ℕ)
    (hk : ((PD.p : ℕ) : O) ^ k • x ∈ NL W T Pt π' Eπ h' c) : x ∈ NL W T Pt π' Eπ h' c := by
  obtain ⟨m, a, y, hr⟩ := MLE.rep_exists W T π' Eπ h' c hx
  have hr' := MLE.rep_smul W T π' Eπ h' c hr (W.AΔ.algebraMap_mem (((PD.p : ℕ) : O) ^ k))
  rw [← MLE.smul_eq_smulLA] at hr'
  have hg := good_all W T Pt π' Eπ h' c hwd hk hr'
  refine Submodule.subset_span ⟨m, a, y, hr, fun τ ζ hpt i => ?_⟩
  have h1 := hg τ ζ hpt i
  have e : expS W T c ζ (fun j => ((⟨algebraMap O (LetA O n) (((PD.p : ℕ) : O) ^ k) * a j,
      W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (a j).2⟩ : ↥W.AΔ) : LetA O n)) y =
      algebraMap O LL (((PD.p : ℕ) : O) ^ k) • expS W T c ζ (fun j => (a j : LetA O n)) y :=
    expS_alg_mul W T c ζ _ _ y
  rw [e, Pi.smul_apply] at h1
  exact (Submodule.smul_mem_iff _ (by rw [map_pow]; exact pow_ne_zero _ hp)).1 h1
end Formalism.MainNotions.N.Ln34.MLF
