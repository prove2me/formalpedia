-- Prove2me | Theorems.hex_03.hex_9e.Thm_GroundTheory_PAdicHodge_ACris_toBDeRhamPlus_factorial_mul_dpow
-- name    : GroundTheory.PAdicHodge.ACris.toBDeRhamPlus_factorial_mul_dpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:53:57.675813+00:00
-- url     : https://prove2.me/theorems/039e5aa7-de6a-58ef-98b4-edde7f42c06e
-- title:
--   ACris: to BDe Rham Plus factorial mul dpow
-- statement:
--   The ACris construction uses the to BDe Rham Plus factorial mul dpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisBdRGalois.lean#L148-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ACrisBdRGalois.lean#L148-L168

import Mathlib
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector IsLocalRing
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.ACris.toBDeRhamPlus_factorial_mul_dpow (x : AInf ℂ_[p] p) (n : ℕ) :
    toBDeRhamPlus (normInteger ℂ_[p]) p ((n.factorial : 𝔸) * dpow (n + 1) x) =
      algebraMap ℚ 𝔹 (1 / (n + 1 : ℚ)) * wittToBDeRhamPlus (normInteger ℂ_[p]) p x ^ (n + 1) := by sorry
