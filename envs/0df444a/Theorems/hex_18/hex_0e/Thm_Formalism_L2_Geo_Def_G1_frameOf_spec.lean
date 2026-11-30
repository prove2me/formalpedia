-- Prove2me | Theorems.hex_18.hex_0e.Thm_Formalism_L2_Geo_Def_G1_frameOf_spec
-- name    : Formalism.L2.Geo.Def.G1.frameOf_spec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:49:13.538246+00:00
-- url     : https://prove2.me/theorems/180ef1f8-a407-5d3a-a0c2-3ed7f1063ea4
-- title:
--   G1: frame Of spec
-- statement:
--   The G1 construction uses the frame Of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/ExistsFrameOfSig.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeometryDefinitions/ExistsFrameOfSig.lean#L42-L46

import Definitions.hex_14.hex_af.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_GlobLatUnimod
import Definitions.hex_37.hex_81.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_SingleFacts
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_be.hex_63.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ExistsFrameOfSig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.HN
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def Formalism.L2.Geo.Def.G1

theorem Formalism.L2.Geo.Def.G1.frameOf_spec {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : ∃ Y : Matrix ι ι ℂ, IsUnit Y.det ∧ (Y⁻¹).conjTranspose * Y⁻¹ = M) :
    IsUnit (frameOf M).det ∧ ((frameOf M)⁻¹).conjTranspose * (frameOf M)⁻¹ = M := by sorry
