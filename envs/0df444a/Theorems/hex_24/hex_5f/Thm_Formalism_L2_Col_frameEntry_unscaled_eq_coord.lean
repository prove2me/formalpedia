-- Prove2me | Theorems.hex_24.hex_5f.Thm_Formalism_L2_Col_frameEntry_unscaled_eq_coord
-- name    : Formalism.L2.Col.frameEntry_unscaled_eq_coord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:19:02.808094+00:00
-- url     : https://prove2.me/theorems/245ff3cb-0ef4-5822-a14d-ab7e118f0063
-- title:
--   Col: frame Entry unscaled eq coord
-- statement:
--   The Col construction uses the frame Entry unscaled eq coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L127-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L127-L138

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_af.hex_6f.Thm_Formalism_L2_Col_symFIdx_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.frameEntry_unscaled_eq_coord (q : ℕ) {k₀ c' n' c n : ℕ} (hk' : k₀ ≤ n') (hk : k₀ ≤ n) (x : HomE E (n' + c') (n + c)) {p p' : ℕ}
    (hp : p < n + c) (hp' : p' < n' + c') :
    LocE.entB q k₀ c' n' c n 0 0 x p p' =
      x (Pi.single (⟨LocE.fIdx k₀ c' n' p', symFIdx_lt hk' hp'⟩ : Fin (n' + c')) 1) ⟨LocE.fIdx k₀ c n p, symFIdx_lt hk hp⟩ := by sorry
