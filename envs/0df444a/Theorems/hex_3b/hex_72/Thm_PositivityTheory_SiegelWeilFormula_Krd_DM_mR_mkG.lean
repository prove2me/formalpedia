-- Prove2me | Theorems.hex_3b.hex_72.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_mR_mkG
-- name    : PositivityTheory.SiegelWeilFormula.Krd.DM.mR_mkG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:02:30.337896+00:00
-- url     : https://prove2.me/theorems/3b72d222-4ec1-5231-87c6-498890935546
-- title:
--   DM: m R mk G
-- statement:
--   The DM construction uses the m R mk G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/UnitaryGroupInverseFormula.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/UnitaryGroupInverseFormula.lean#L26-L26

import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Definitions.hex_d0.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_UnitaryGroupInverseFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.Krd.DM.mR_mkG (g : M2 n) (hg : InG g) : mR (mkG g hg) = g := by sorry
