-- Prove2me | Theorems.hex_0c.hex_d5.Thm_P2M_GlobalTheory_ZH_ThetaSys_Over__supI_eq_f69479b94956
-- name    : P2M_GlobalTheory_ZH_ThetaSys_Over__supI_eq_f69479b94956
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:14:35.572199+00:00
-- url     : https://prove2.me/theorems/0cd59255-1387-50f5-b7e5-13840b48f474
-- title:
--   P2 M Global Theory ZH Theta Sys Over  sup I eq f69479b94956: P2 M Global Theory ZH Theta Sys Over  sup I eq f69479b94956
-- statement:
--   The P2 M Global Theory ZH Theta Sys Over  sup I eq f69479b94956 construction uses the P2 M Global Theory ZH Theta Sys Over  sup I eq f69479b94956 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsoFreeOrthogonalSupportAndSupISpecializes.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsoFreeOrthogonalSupportAndSupISpecializes.lean#L34-L41

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Definitions.hex_58.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreeOrthogonalSupportAndSupISpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω) (M : RatModel o Ω)

theorem P2M_GlobalTheory_ZH_ThetaSys_Over__supI_eq_f69479b94956 {S : ThetaSys o Ω} {M : RatModel o Ω} {U₀ : M.Z.Opens} (h : S.Over₀ M U₀)
    {ξ : M.Z} (hξ : ξ ∈ U₀) : S.supI M ξ = {x | S.th x ≠ 0} := by sorry

alias «GlobalTheory».«ZH».«ThetaSys».«Over₀».«supI_eq» := P2M_GlobalTheory_ZH_ThetaSys_Over__supI_eq_f69479b94956
