-- Prove2me | Theorems.hex_0c.hex_e7.Thm_Formalism_L2_Col_glc_extChi
-- name    : Formalism.L2.Col.glc_extChi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:07:53.163587+00:00
-- url     : https://prove2.me/theorems/0ce76f01-be13-5fde-8475-9dc16d1ed4ab
-- title:
--   Col: glc ext Chi
-- statement:
--   The Col construction uses the glc ext Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlChi.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlChi.lean#L19-L20

import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
import Definitions.hex_b0.hex_50.Def_Formalism_LocalToGlobal_HermitianForms_DefsChi
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_Columns_TiedGlChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
open Formalism.L2.Forms (kv)
variable {X : Fields} {Pr : Primes X} {hc : Formalism.BasicNotions.CMData X.F X.E} (hPr : Pr.Ok) (S : GSplit (Pr := Pr) hc) {m : ℕ}
  (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ) (hCh : Ch.Ok)

theorem Formalism.L2.Col.glc_extChi {κ K : Type} [CommRing κ] [Field K] {m : ℕ} (χ : Fin m → κˣ →* Kˣ) {a : ℕ} (ha : a < m) : extChi χ a = χ ⟨a, ha⟩ := by sorry
