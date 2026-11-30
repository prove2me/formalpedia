-- Prove2me | Theorems.hex_18.hex_32.Thm_GlobalTheory_EtC_Tr_ev_chainMap
-- name    : GlobalTheory.EtC.Tr.ev_chainMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:13:19.345136+00:00
-- url     : https://prove2.me/theorems/1832a956-8de0-513b-9491-fcbbd96bc788
-- title:
--   Tr: ev chain Map
-- statement:
--   The Tr construction uses the ev chain Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RedCompatOfFiniteEtale.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RedCompatOfFiniteEtale.lean#L26-L32

import Mathlib
import Definitions.hex_36.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsZeroFreeSchOfIsEmpty
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_06.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodSemilinear
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RedCompatOfFiniteEtale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
open GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.Tr.ev_chainMap {X Z : Scheme.{0}} (t : freeSch R X ⟶ freeSch R Z) {I : Cx R} {n : ℤ}
    (α : Cochain ((chains R).obj (sch.obj Z)) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0})
    (y : Sx (sch.obj X) p U) :
    ev ((Cochain.ofHom (chainMap R t)).comp α (zero_add n)) p s h U y =
      Sec.map ((chainsXIso R (sch.obj Z) p).inv ≫ α.v _ _ h) (Sec.map t (freeGen R (yoneda.obj X) U y)) := by sorry
