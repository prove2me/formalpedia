-- Prove2me | Theorems.hex_11.hex_1f.Thm_Formalism_L2_Fam_ThC_cmp_hHom
-- name    : Formalism.L2.Fam.ThC.cmp_hHom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:02:16.968268+00:00
-- url     : https://prove2.me/theorems/111fd491-a0e0-55aa-894f-3253157855ae
-- title:
--   Th C: cmp h Hom
-- statement:
--   The Th C construction uses the cmp h Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L193-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L193-L201

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D}

theorem Formalism.L2.Fam.ThC.cmp_hHom (τ : D.what₂.Tau) (x y : WA V W) : cmpAt D τ (hHom V W x y) =
    if V.rank ≤ W.rank then ((x.map (cmpAt D τ))ᴴ * (gramAt D V τ)ᵀ * y.map (cmpAt D τ) * (gramAt D W τ)ᵀ).trace
    else ((x.map (cmpAt D τ))ᴴ * gramAt D V τ * y.map (cmpAt D τ) * gramAt D W τ).trace := by sorry
