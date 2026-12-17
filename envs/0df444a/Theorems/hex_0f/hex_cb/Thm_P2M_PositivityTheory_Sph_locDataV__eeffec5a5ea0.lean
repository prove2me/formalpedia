-- Prove2me | Theorems.hex_0f.hex_cb.Thm_P2M_PositivityTheory_Sph_locDataV__eeffec5a5ea0
-- name    : P2M_PositivityTheory_Sph_locDataV__eeffec5a5ea0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:10:20.890656+00:00
-- url     : https://prove2.me/theorems/0fcbc6e4-98d6-5a4f-acd4-6302f6cd386e
-- title:
--   P2 M Positivity Theory Sph loc Data V  eeffec5a5ea0: P2 M Positivity Theory Sph loc Data V  eeffec5a5ea0
-- statement:
--   The P2 M Positivity Theory Sph loc Data V  eeffec5a5ea0 construction uses the P2 M Positivity Theory Sph loc Data V  eeffec5a5ea0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/LocDataVAlt.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/LocDataVAlt.lean#L21-L43

import Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertLocalUniformizerImports
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalChartInertPlaceUnitaryPairStatement
import Definitions.hex_c8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceLocalHeisenbergEndomorphismStatement
import Definitions.hex_77.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalHeisenbergOperatorsLawStatement
import Definitions.hex_a9.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceVacuumIsLocalVacuumChartStatement
import Definitions.hex_af.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearModelOppositeLagrangianUnitaryOpStatement
import Definitions.hex_fa.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanHeisenbergTranslatesVacuumInertPlaceStatement
import Definitions.hex_9d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalWeilHomFinitePlaceStatement
import Definitions.hex_7d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceWeilNormalisesHeisenbergStatement
import Definitions.hex_51.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceIntegralUnitaryPointsFixVacuumStatement
import Definitions.hex_a1.hex_7c.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocDataVAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.KFinLoc

theorem P2M_PositivityTheory_Sph_locDataV__eeffec5a5ea0 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
    (hTr : IsTriple B G X om om') {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} (hw : Formalism.UG.IsInertAt F E v w)
    (hv : v ∉ X.T) : LocData G.M' om' v := by sorry

alias «PositivityTheory».«Sph».«locDataV'» := P2M_PositivityTheory_Sph_locDataV__eeffec5a5ea0
