-- Prove2me | Theorems.hex_3e.hex_2c.Thm_Formalism_MainNotions_exists_good_of_conditions
-- name    : Formalism.MainNotions.exists_good_of_conditions
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:54:58.290417+00:00
-- url     : https://prove2.me/theorems/3e2cc478-0c83-5ec2-9c0b-127207f44802
-- title:
--   Main Notions: exists good of conditions
-- statement:
--   The Main Notions construction uses the exists good of conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L239-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L239-L270

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions
open Classical

theorem Formalism.MainNotions.exists_good_of_conditions (D : D7) (I : TwIn D) (twI : D.what₂.places.Pl → D.ntw.Tw)
    (sd : D.what₂.places.Pl → Bool) (hconds : IntegralHeckeForms.aux₃ D (BlochKatoReduction.bk0 D) I.E I.N0)
    (hset : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) (twI w))
    (hI : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → I.Ok (twI w))
    (hW1 : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → D.ntw.NonzeroIndexPlace (twI w)) :
    ∃ (Q : D.what₂.places.Pl → Finset (PlE D.host)) (k' : D.what₂.places.Pl → ℕ)
      (psi' : ∀ w, D.ntw.RCG (twI w) (Q w) →* (D.ntw.Ok (twI w) (k' w))ˣ),
      (∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → TwGoodOne D I (twI w) (sd w) (Q w) (k' w) (psi' w)) ∧
      ∀ w w', twI w' = twI w →
        twPack D (twI w') (sd w') (Q w') (k' w') (psi' w') = twPack D (twI w) (sd w) (Q w) (k' w) (psi' w) := by sorry
