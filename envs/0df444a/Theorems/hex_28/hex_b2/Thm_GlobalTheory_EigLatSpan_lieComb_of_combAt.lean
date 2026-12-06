-- Prove2me | Theorems.hex_28.hex_b2.Thm_GlobalTheory_EigLatSpan_lieComb_of_combAt
-- name    : GlobalTheory.EigLatSpan.lieComb_of_combAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:56:38.393872+00:00
-- url     : https://prove2.me/theorems/28b2db00-d896-5ac8-9000-3a78e486e6c8
-- title:
--   Eig Lat Span: lie Comb of comb At
-- statement:
--   The Eig Lat Span construction uses the lie Comb of comb At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletedEigenLatticeLeSpanIntegralFrame.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletedEigenLatticeLeSpanIntegralFrame.lean#L16-L31

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLetterIntegralInIntegralEigenbasis
import Definitions.hex_40.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedEigenLatticeLeSpanIntegralFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.Frames
open Limits MonObj
noncomputable section
open GlobalTheory GlobalTheory.EigLatSpan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.EigLatSpan.lieComb_of_combAt {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {S : Type} [CommRing S]
    {x : Sp S ⟶ Xo.X} {t : SAB H (Sp S)} (m : SABMap t Xo.univ.t x) {k : ℕ} (q : Fin k → (epsR S ⟶ t.G))
    (a : Fin k → S) (z : epsR S ⟶ t.G) (h : IsCombAt x (fun j => (q j).left ≫ m.φ) a (z.left ≫ m.φ)) :
    IsLieComb a q z := by sorry
