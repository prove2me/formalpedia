-- Prove2me | Theorems.hex_0e.hex_ba.Thm_P2M_PositivityTheory_Lord_two_le_absNorm__64560f76be00
-- name    : P2M_PositivityTheory_Lord_two_le_absNorm__64560f76be00
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:36:27.224682+00:00
-- url     : https://prove2.me/theorems/0eba4f0e-33b3-5ebd-8d54-abe67855d139
-- title:
--   P2 M Positivity Theory Lord two le abs Norm  64560f76be00: P2 M Positivity Theory Lord two le abs Norm  64560f76be00
-- statement:
--   The P2 M Positivity Theory Lord two le abs Norm  64560f76be00 construction uses the P2 M Positivity Theory Lord two le abs Norm  64560f76be00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/SummablePrimesRpow.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/SummablePrimesRpow.lean#L48-L53

import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DedekindZetaEulerProductMulSubOneEntireNeZero
import Definitions.hex_00.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneSubRePosOfNormLeHalf
import Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_SummablePrimesRpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open PositivityTheory PositivityTheory.Lord

theorem P2M_PositivityTheory_Lord_two_le_absNorm__64560f76be00 (K : Type) [Field K] [NumberField K] (P : HeightOneSpectrum (𝓞 K)) :
    2 ≤ Ideal.absNorm P.asIdeal := by sorry

alias «PositivityTheory».«Lord».«two_le_absNorm'» := P2M_PositivityTheory_Lord_two_le_absNorm__64560f76be00
