-- Prove2me | Theorems.hex_20.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_smul
-- name    : Formalism.RepresentationBoundsCohomology.JW.lc_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:05:26.372337+00:00
-- url     : https://prove2.me/theorems/20d83b3a-1521-4ccb-a0c2-3c5709eba43c
-- title:
--   JW: lc smul
-- statement:
--   The JW construction uses the lc smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L101-L103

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

theorem Formalism.RepresentationBoundsCohomology.JW.lc_smul (jS : As →+* (ι → A)) {r : ℕ} (b : Fin r → ι → D) (a : As) (c : Fin r → As) :
    lc jS b (a • c) = jS a • lc jS b c := by sorry
