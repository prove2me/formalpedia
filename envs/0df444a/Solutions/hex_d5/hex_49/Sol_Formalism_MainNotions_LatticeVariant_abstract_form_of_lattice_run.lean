-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.abstract_form_of_lattice_run
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:45:19.115058+00:00
-- url     : https://prove2.me/submissions/f8d091f6-3f6b-4088-a70b-1d00c8ed24eb

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_7e.hex_90.Thm_P2M_Formalism_MainNotions_LatticeVariant_sIdx_mono__3ce3cc6b6806
import Theorems.hex_76.hex_ef.Thm_Formalism_MainNotions_LatticeVariant_Pack_isLatIn_B
import Theorems.hex_3c.hex_97.Thm_Formalism_MainNotions_LatticeVariant_run_packs
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism.MainNotions.IntegralHeckeForms (HkIdx hkO TwOK T3 IsLatIn sIdx specU)
open Formalism.MainNotions.BlochKatoReduction.Gen (psiAt nval SetHyp PsiOk partA partAT partC partD)
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} {Y : NExp D.R D.host D.what₂ D.LL0 N X}
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution (bkP : Formalism.MainNotions.BlochKatoReduction.Gen.BKPh X) (N0 : X.Tw → ℕ)
    (hmain : ∀ i, X.NonzeroIndexPlace i → ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b (p : Pack Y i j b), p.Main) (h2 : SelmerSeriesChoice Y bkP N0) :
    Formalism.MainNotions.IntegralHeckeForms.TwistingCharacterExistence Y bkP N0 := by
  intro i hi hS eps' he F hF A0
  obtain ⟨Q, k', ψ', M, χ, hPsi, _, hχ, _, hAT, hC, hD, epsB, h0, hs, hb⟩ :=
    run_packs bkP N0 h2 i hi hS eps' he A0 (fun x => packAB F x.1.1 x.2 (hF x.1.1 x.1.2 x.2))
      (fun x => hmain i hi x.1.1 x.1.2 x.2 _)
  refine ⟨Q, k', ψ', hPsi, hAT, hC, hD, M, χ, hχ, epsB, h0, hs, ?_⟩
  intro j hj b Tψ hT hmem
  obtain ⟨hl, hi⟩ := hb (⟨j, hj⟩, b)
  have hle : (packAB F j b (hF j hj b)).Yl Q M k' (psiAt b χ) ≤ Tψ := by
    unfold Pack.Yl
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact hmem a ha
  exact (sIdx_mono' (X.l i) ((packAB F j b (hF j hj b)).isLatIn_B k') hl hT hle).trans hi
end Formalism.MainNotions.LatticeVariant
