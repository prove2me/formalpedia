-- Prove2me | Theorems.hex_15.hex_ea.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_add
-- name    : Formalism.RepresentationBoundsCohomology.JW.lc_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T20:13:23.884354+00:00
-- url     : https://prove2.me/theorems/15ea9048-90ee-4a4d-aec9-28e7f82d3ac0
-- title:
--   JW: lc add
-- statement:
--   The JW construction uses the lc add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L93-L95

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {A : Type} [CommRing A] {ι : Type} {D : Type} [AddCommGroup D] [Module A D]
  {As : Type} [CommRing As]

theorem Formalism.RepresentationBoundsCohomology.JW.lc_add (jS : As →+* (ι → A)) {r : ℕ} (b : Fin r → ι → D) (c c' : Fin r → As) :
    lc jS b (c + c') = lc jS b c + lc jS b c' := by sorry
