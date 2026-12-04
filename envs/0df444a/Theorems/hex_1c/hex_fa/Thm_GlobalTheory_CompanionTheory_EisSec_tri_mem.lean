-- Prove2me | Theorems.hex_1c.hex_fa.Thm_GlobalTheory_CompanionTheory_EisSec_tri_mem
-- name    : GlobalTheory.CompanionTheory.EisSec.tri_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:25:12.852487+00:00
-- url     : https://prove2.me/theorems/1cfab4dd-ae91-58f7-85cc-913242ab85de
-- title:
--   Eis Sec: tri mem
-- statement:
--   The Eis Sec construction uses the tri mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L263-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L263-L275

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R]
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Ad E R} {ε : ℤˣ}
variable [TopologicalSpace R] {ν : 𝔸[F] →+* R} {r : R → 𝔸[F]} {δ : Eˣ} {α : IdeleGroup F} {ω : HeckeCharacter F}

theorem GlobalTheory.CompanionTheory.EisSec.tri_mem {K : Type} [CommRing K] (S : Subring K) {a b : K} (ha : a ∈ S) (hb : b ∈ S) (x y : ι ⊕ ι) :
    (tri a b : Matrix (ι ⊕ ι) (ι ⊕ ι) K) x y ∈ S := by sorry
