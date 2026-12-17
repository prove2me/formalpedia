-- Prove2me | Theorems.hex_01.hex_91.Thm_P2M_GlobalTheory_CechKS_prism_sub__5e6175d71688
-- name    : P2M_GlobalTheory_CechKS_prism_sub__5e6175d71688
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:07:28.255755+00:00
-- url     : https://prove2.me/theorems/01911fed-1776-54e3-b5a9-cadeebc1db46
-- title:
--   P2 M Global Theory Cech KS prism sub  5e6175d71688: P2 M Global Theory Cech KS prism sub  5e6175d71688
-- statement:
--   The P2 M Global Theory Cech KS prism sub  5e6175d71688 construction uses the P2 M Global Theory Cech KS prism sub  5e6175d71688 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCechRepresentativeChernClassTangentValue.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCechRepresentativeChernClassTangentValue.lean#L54-L58

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundarySndTr
import Definitions.hex_d8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormAbelianVarietyTranslateValue
import Definitions.hex_d4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogChernCocycleContractionInvariantFieldTrivialiStatement
import Definitions.hex_3f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechRepresentativeChernClassTangentValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechKS
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]

theorem P2M_GlobalTheory_CechKS_prism_sub__5e6175d71688 {I : Type} {U : I → A.left.Opens} (z z' : C2 (OSmall U)) {v : epsR K ⟶ A}
    (hv : IsTangent v) {P Q : GPt A} (φ : P.Hom Q) (h : ∃ i, P.In (U i)) :
    prism (z - z') hv φ h = prism z hv φ h - prism z' hv φ h := by sorry

alias «GlobalTheory».«CechKS».«prism_sub'» := P2M_GlobalTheory_CechKS_prism_sub__5e6175d71688
