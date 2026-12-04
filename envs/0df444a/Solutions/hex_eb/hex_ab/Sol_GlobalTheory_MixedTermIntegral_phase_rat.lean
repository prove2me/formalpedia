-- Prove2me | solution 1 for GlobalTheory.MixedTermIntegral.phase_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:30:14.017408+00:00
-- url     : https://prove2.me/submissions/c308d8dd-0a7a-4e89-ac45-42b771d600cf

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_0e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermHeisenbergIsotropicCharacterStatement
import Definitions.hex_36.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelHeisenbergPhaseEqCexpRealPointsStatement
import Definitions.hex_3b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpenSubgroupTranslateHeightBoundStatement
import Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SymplecticAdelicFormBiadditiveAlternatingRationa
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_9a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedModelTermBoundedDenominatorsMovedLevel
import Theorems.hex_36.hex_3f.Thm_GlobalTheory_MixedTermIntegral_isoPart_rat
import Theorems.hex_6f.hex_bb.Thm_GlobalTheory_SymplecticOrthogonalSesquilinear_symplO_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixedTermIntegral
variable {D : D7}
namespace GlobalTheory.MixedTermIntegral
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsCharAF D.host.F ψ) (V W : HSp D) {r : ℕ}
    (C C' : Matrix (Fin V.rank) (Fin r) D.host.E) (y x : Matrix (Fin W.rank) (Fin r) D.host.E) :
    phase ψ V W C C' y (x.map (incA D)) = 1 := by
  unfold phase
  rw [isoPart_rat, isoPart_rat]
  obtain ⟨a, ha⟩ := GlobalTheory.SymplecticOrthogonalSesquilinear.symplO_rat D V W (y * (adj D C' * V.gram)) (x * (adj D C * V.gram))
  rw [ha]
  exact hψ.2.2.1 a
end GlobalTheory.MixedTermIntegral
