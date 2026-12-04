-- Prove2me | Theorems.hex_33.hex_1c.Thm_GlobalTheory_LevelHecke_AboveSum_eq_of_ker
-- name    : GlobalTheory.LevelHecke.AboveSum.eq_of_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:31:43.715649+00:00
-- url     : https://prove2.me/theorems/331c9fea-d9e8-5d31-b01d-1596aaffb19d
-- title:
--   Above Sum: eq of ker
-- statement:
--   The Above Sum construction uses the eq of ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumPairsAboveEqAffineHyperplane.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumPairsAboveEqAffineHyperplane.lean#L43-L52

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumPairsAboveEqAffineHyperplane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.AboveSum
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]

theorem GlobalTheory.LevelHecke.AboveSum.eq_of_ker {res : R →+* k} (hres : Function.Surjective res) {q q' : Pr R V k} {Λ : Submodule R V}
    (h : q.Ok res) (hk : q.IsKer Λ) (h' : q'.Ok res) (hk' : q'.IsKer Λ) {e e' : V} (he : q.f e = 1)
    (he' : q'.f e' = 1) (hd : e - e' ∈ Λ) : q = q' := by sorry
