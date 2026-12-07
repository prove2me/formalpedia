-- Prove2me | Theorems.hex_44.hex_bd.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_at_toCols__336b3d0a7dcb
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_at_toCols__336b3d0a7dcb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:42:52.100722+00:00
-- url     : https://prove2.me/theorems/44bddd98-9696-54e6-9128-f280fe2caaa5
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK at to Cols  336b3d0a7dcb: P2 M Positivity Theory Siegel Weil Formula KK at to Cols  336b3d0a7dcb
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK at to Cols  336b3d0a7dcb construction uses the P2 M Positivity Theory Siegel Weil Formula KK at to Cols  336b3d0a7dcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FirstFrameHalfEqMul.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FirstFrameHalfEqMul.lean#L48-L49

import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
import Definitions.hex_43.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CommuteOfUnitaryConjugate
import Definitions.hex_0b.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FrameBlockPairingSign
import Definitions.hex_47.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FirstFrameHalfEqMul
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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_at_toCols__336b3d0a7dcb {α β γ : Type} {u : Matrix α (β ⊕ γ) (AE F E)} (hu : At (evI F) u) : At (evI F) u.toCols₁ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«at_toCols₁» := P2M_PositivityTheory_SiegelWeilFormula_KK_at_toCols__336b3d0a7dcb
