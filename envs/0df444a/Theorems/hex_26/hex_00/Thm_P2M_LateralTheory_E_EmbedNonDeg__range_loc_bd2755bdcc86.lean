-- Prove2me | Theorems.hex_26.hex_00.Thm_P2M_LateralTheory_E_EmbedNonDeg__range_loc_bd2755bdcc86
-- name    : P2M_LateralTheory_E_EmbedNonDeg__range_loc_bd2755bdcc86
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:11.814425+00:00
-- url     : https://prove2.me/theorems/2600e569-b2e4-5151-9bcd-787864844cfc
-- title:
--   P2 M Lateral Theory E Embed Non Deg  range loc bd2755bdcc86: P2 M Lateral Theory E Embed Non Deg  range loc bd2755bdcc86
-- statement:
--   The P2 M Lateral Theory E Embed Non Deg  range loc bd2755bdcc86 construction uses the P2 M Lateral Theory E Embed Non Deg  range loc bd2755bdcc86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L42-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L42-L77

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_2d.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDegOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
  LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.EmbedNonDeg₂

theorem P2M_LateralTheory_E_EmbedNonDeg__range_loc_bd2755bdcc86 {A K : Type} [CommRing A] [Field K] [Algebra A K] {Z : Scheme.{0}} {U W : Z.Opens}
    (hU : IsAffineOpen U) (s : Γ(Z, U)) (hW : Z.basicOpen s = W) (hle : W ≤ U)
    (φU : Γ(Z, U) →+* K) (φW : Γ(Z, W) →+* K)
    (hres : ∀ x, φW (Z.presheaf.map (homOfLE hle).op x) = φU x) (B : Subalgebra A K)
    (hB : ∀ k, k ∈ B ↔ ∃ x, φU x = k) (hs : φU s ≠ 0) (hinv : (φU s)⁻¹ ∈ φW.range) :
    φW.range = (AdjoinInv B (φU s)).toSubring := by sorry

alias «LateralTheory».«E».«EmbedNonDeg₂».«range_loc» := P2M_LateralTheory_E_EmbedNonDeg__range_loc_bd2755bdcc86
