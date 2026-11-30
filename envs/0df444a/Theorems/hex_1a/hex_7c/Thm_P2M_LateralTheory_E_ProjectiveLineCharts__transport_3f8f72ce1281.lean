-- Prove2me | Theorems.hex_1a.hex_7c.Thm_P2M_LateralTheory_E_ProjectiveLineCharts__transport_3f8f72ce1281
-- name    : P2M_LateralTheory_E_ProjectiveLineCharts__transport_3f8f72ce1281
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:40.220381+00:00
-- url     : https://prove2.me/theorems/1a7caed1-2b39-54bc-b3f8-d8ea7cd42358
-- title:
--   P2 M Lateral Theory E Projective Line Charts  transport 3f8f72ce1281: P2 M Lateral Theory E Projective Line Charts  transport 3f8f72ce1281
-- statement:
--   The P2 M Lateral Theory E Projective Line Charts  transport 3f8f72ce1281 construction uses the P2 M Lateral Theory E Projective Line Charts  transport 3f8f72ce1281 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjectiveLineTwoAffineChartsPolynomialGenerated.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjectiveLineTwoAffineChartsPolynomialGenerated.lean#L32-L45

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.ProjectiveLineCharts₂

theorem P2M_LateralTheory_E_ProjectiveLineCharts__transport_3f8f72ce1281 {X Y : Scheme.{0}} (g : X ⟶ Y) {U V : Y.Opens} (s : Γ(Y, U)) (s' : Γ(Y, V))
    (h1 : U ⊔ V = ⊤) (h2 : Y.basicOpen s = U ⊓ V) (h3 : Y.basicOpen s' = U ⊓ V)
    (h4 : Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s *
      Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op s' = 1) :
    g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤ ∧ X.basicOpen (g.app U s) = g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ∧
    X.basicOpen (g.app V s') = g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ∧
    X.presheaf.map (homOfLE (inf_le_left : g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U)).op (g.app U s) *
      X.presheaf.map (homOfLE (inf_le_right : g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V ≤ g ⁻¹ᵁ V)).op (g.app V s') = 1 := by sorry

alias «LateralTheory».«E».«ProjectiveLineCharts₂».«transport» := P2M_LateralTheory_E_ProjectiveLineCharts__transport_3f8f72ce1281
