-- Prove2me | Theorems.hex_1a.hex_d0.Thm_Formalism_L2_Col_qbK_conj
-- name    : Formalism.L2.Col.qbK_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:37:38.785381+00:00
-- url     : https://prove2.me/theorems/1ad00787-c785-5090-8cc3-b9c5588dccdf
-- title:
--   Col: qb K conj
-- statement:
--   The Col construction uses the qb K conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQGrp.lean#L87-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQGrp.lean#L87-L99

import Definitions.hex_29.hex_41.Def_Formalism_LocalToGlobal_Columns_TwQCmp
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Definitions.hex_44.hex_92.Def_Formalism_LocalToGlobal_Columns_TwQGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

theorem Formalism.L2.Col.qbK_conj {c : Kv} {k h : GL (Fin n) Kv} (hk : k ∈ qbK c) (h1 : qbInt (h : Matrix (Fin n) (Fin n) Kv))
    (h2 : qbInt ((h⁻¹ : GL (Fin n) Kv) : Matrix (Fin n) (Fin n) Kv)) : h⁻¹ * k * h ∈ qbK c := by sorry
