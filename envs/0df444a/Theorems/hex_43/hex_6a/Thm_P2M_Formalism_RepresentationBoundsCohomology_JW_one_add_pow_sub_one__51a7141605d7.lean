-- Prove2me | Theorems.hex_43.hex_6a.Thm_P2M_Formalism_RepresentationBoundsCohomology_JW_one_add_pow_sub_one__51a7141605d7
-- name    : P2M_Formalism_RepresentationBoundsCohomology_JW_one_add_pow_sub_one__51a7141605d7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:44:14.254724+00:00
-- url     : https://prove2.me/theorems/436a7bca-0ad6-4bcc-9edb-ae122a6d1dbd
-- title:
--   P2 M Formalism Representation Bounds Cohomology JW one add pow sub one  51a7141605d7: P2 M Formalism Representation Bounds Cohomology JW one add pow sub one  51a7141605d7
-- statement:
--   The P2 M Formalism Representation Bounds Cohomology JW one add pow sub one  51a7141605d7 construction uses the P2 M Formalism Representation Bounds Cohomology JW one add pow sub one  51a7141605d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L9-L14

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

theorem P2M_Formalism_RepresentationBoundsCohomology_JW_one_add_pow_sub_one__51a7141605d7 {R : Type} [CommRing R] (x : R) (n : ℕ) :
    (1 + x) ^ n - 1 = x * ∑ k ∈ Finset.range n, ((n.choose (k + 1) : ℕ) : R) * x ^ k := by sorry

alias «Formalism».«RepresentationBoundsCohomology».«JW».«one_add_pow_sub_one'» := P2M_Formalism_RepresentationBoundsCohomology_JW_one_add_pow_sub_one__51a7141605d7
