-- Prove2me | Theorems.hex_45.hex_b6.Thm_Formalism_L2_NCov_val_eq_zero_of_not_dvd
-- name    : Formalism.L2.NCov.val_eq_zero_of_not_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:23.568164+00:00
-- url     : https://prove2.me/theorems/45b69dbd-9d86-5f22-9aa1-cd60ef61410b
-- title:
--   NCov: val eq zero of not dvd
-- statement:
--   The NCov construction uses the val eq zero of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverStdB.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverStdB.lean#L47-L56

import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_f7.hex_a7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverPoly
import Definitions.hex_50.hex_e5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverVal
import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End Polynomial
open Formalism Formalism.L2 Formalism.L2.NCov

theorem Formalism.L2.NCov.val_eq_zero_of_not_dvd {F : Type*} [Field F] (v : AddValuation F (WithTop ℤ)) {l : ℕ} (hl : l.Prime)
    (hvl : 0 < v (l : F)) (d : ℕ) (hd : ¬ l ∣ d) : v (d : F) = 0 := by sorry
