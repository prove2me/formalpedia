-- Prove2me | Theorems.hex_33.hex_a6.Thm_P2M_GlobalTheory_CharValCompare_sig_chiDet__2e04e3e67ea2
-- name    : P2M_GlobalTheory_CharValCompare_sig_chiDet__2e04e3e67ea2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:28:04.114776+00:00
-- url     : https://prove2.me/theorems/33a6b78f-4690-560e-9934-389340e4883b
-- title:
--   P2 M Global Theory Char Val Compare sig chi Det  2e04e3e67ea2: P2 M Global Theory Char Val Compare sig chi Det  2e04e3e67ea2
-- statement:
--   The P2 M Global Theory Char Val Compare sig chi Det  2e04e3e67ea2 construction uses the P2 M Global Theory Char Val Compare sig chi Det  2e04e3e67ea2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L284-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L284-L285

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7} {Z : Dat} {s : Seam D Z.X} {χ : TaylorLogMetric.IdE D → ℂ}
  {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} {S : Set ℕ}
  {mu : Tup Z.X.F Z.X.E Z.X.K S} {cst : LocCst Z.X (rowSG Z.Pr sel mu)}

theorem P2M_GlobalTheory_CharValCompare_sig_chiDet__2e04e3e67ea2 (hs : s.Ok) (hK : CharacterValuation.ChiInK s χ) {n : ℕ} {N : Submodule (𝓞 Z.X.E) (Sp Z.X.E n)} (hN : IsSdLat N) :
    ScalarCharacterTwist.chiDet s χ N = s.σ₀ (CharacterValuation.chiDet s χ N) := by sorry

alias «GlobalTheory».«CharValCompare».«sig_chiDet'» := P2M_GlobalTheory_CharValCompare_sig_chiDet__2e04e3e67ea2
