-- Prove2me | Theorems.hex_0d.hex_df.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_symplecticForm_coordinates
-- name    : PositivityTheory.SiegelWeilFormula.TBij.Adp.symplecticForm_coordinates
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:48:44.838599+00:00
-- url     : https://prove2.me/theorems/0ddfb3a4-9a56-5859-b852-7df54ced9011
-- title:
--   Adp: symplectic Form coordinates
-- statement:
--   The Adp construction uses the symplectic Form coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/SymplecticFormCoordinates.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaBijections/SymplecticFormCoordinates.lean#L99-L102

import Definitions.hex_31.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SySmulRight
import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable (d : SD σ)

theorem PositivityTheory.SiegelWeilFormula.TBij.Adp.symplecticForm_coordinates {κ : Type} [Fintype κ] (τ : κ ≃ Ix d) (w w' : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E)) :
    om (c0 d τ w) (c0 d τ w') = sy d w w' := by sorry
