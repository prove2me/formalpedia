-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CutOff.hasCompactSupport_etaOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:34:43.051481+00:00
-- url     : https://prove2.me/submissions/69ea8f65-4f41-4bec-b48e-7adfe8ab431f

import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_2f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicLatticeOpenCompactStatement
import Definitions.hex_a2.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorAdelicLatticeCompactStatement
import Definitions.hex_dd.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxFourierIntegralBoundStatement
import Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProductStatement
import Definitions.hex_57.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaarStatement
import Definitions.hex_bd.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCharacterRealPairingStatement
import Definitions.hex_36.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiffStatement
import Definitions.hex_8f.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportEtaOf
import Theorems.hex_cf.hex_c4.Thm_GlobalTheory_CompanionTheory_CutOff_boxL_isCompact
import Theorems.hex_3e.hex_71.Thm_GlobalTheory_CompanionTheory_CutOff_etaOf_ne
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CutOff
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace GlobalTheory.CompanionTheory.CutOff
theorem _root_.solution {b : (Fin k → Cinf E) → ℝ} (hb : HasCompactSupport b) {L : Set (Af E)}
    (h : IsCompact L) : HasCompactSupport (etaOf (k := k) b L) := by
  let Ψ : (Fin k → Cinf E) × (Fin k → Af E) → (Fin k → Ad E) :=
    fun p i => ((infEq E (p.1 i), p.2 i) : InfiniteAdeleRing E × Af E)
  have hΨ : Continuous Ψ := continuous_pi fun i =>
    (((continuous_infEq E).comp (by fun_prop : Continuous fun p : (Fin k → Cinf E) × (Fin k → Af E) => p.1 i)).prodMk
      (by fun_prop : Continuous fun p : (Fin k → Cinf E) × (Fin k → Af E) => p.2 i) :)
  refine HasCompactSupport.intro (((hb.isCompact).prod (boxL_isCompact h (eRow (Af E) k))).image hΨ) fun y hy => ?_
  by_contra h0
  obtain ⟨h1, h2⟩ := etaOf_ne h0
  refine hy ⟨((fun i => pInf E (y i)), fun i => pFin E (y i)), ⟨subset_tsupport _ h1, h2⟩, ?_⟩
  funext i
  exact ad_ext ((infEq E).symm_apply_apply _) rfl
end GlobalTheory.CompanionTheory.CutOff
