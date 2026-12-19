-- Prove2me | Theorems.hex_3c.hex_9e.Thm_UpperTheory_V_Z_Kato_Nb_DistLift_sc1
-- name    : UpperTheory.V.Z.Kato.Nb.DistLift.sc1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:24:45.604368+00:00
-- url     : https://prove2.me/theorems/3c9e90bd-9539-50b5-bd3b-b6a394314074
-- title:
--   Dist Lift: sc1
-- statement:
--   The Dist Lift construction uses the sc1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/XiDist.lean#L22-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/EulerFactorBounds/XiDist.lean#L22-L51

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_57.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KmapComp
import Definitions.hex_c8.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_SCls
import Definitions.hex_67.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_XiDist
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Nb
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb UpperTheory.V.Z.Kato.Nb.DistLift
variable {l N M₀ : ℕ} [NeZero l] [NeZero N] [NeZero M₀] [NeZero (l * M₀)] [NeZero (N * M₀)] [NeZero (N * (l * M₀))]

theorem UpperTheory.V.Z.Kato.Nb.DistLift.sc1 (j : ℕ) (hN : Nat.Coprime l N) (hj : Nat.Coprime l j) (h : N * M₀ ∣ N * (l * M₀))
    (s : ZMod (N * M₀)) (t : ZMod (l * M₀))
    (ht : ZMod.castHom (dvd_mul_left M₀ l) (ZMod M₀) t = ((j * s.val : ℕ) : ZMod M₀)) :
    ∃! s' : ZMod (N * (l * M₀)), ZMod.castHom h (ZMod (N * M₀)) s' = s ∧ ((j * s'.val : ℕ) : ZMod (l * M₀)) = t := by sorry
