-- Prove2me | Theorems.hex_04.hex_9a.Thm_GlobalTheory_MidBlockCell_isSubquotient_twist_comp_of_equiv
-- name    : GlobalTheory.MidBlockCell.isSubquotient_twist_comp_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:32.756489+00:00
-- url     : https://prove2.me/theorems/049aaa55-948a-5010-ab6c-e20b198ce382
-- title:
--   Mid Block Cell: is Subquotient twist comp of equiv
-- statement:
--   The Mid Block Cell construction uses the is Subquotient twist comp of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetInducedCharFiltration.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetInducedCharFiltration.lean#L37-L41

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_1c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientTwistFiltrationStatement
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationSigmaEquivReindexStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixRelativeModulusStatement
import Definitions.hex_91.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusMiddleBlockDetStatement
import Definitions.hex_c4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedTwistEquivStatement
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProdStatement
import Definitions.hex_2e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetInducedCharFiltration
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.MidBlockCell
open GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock

theorem GlobalTheory.MidBlockCell.isSubquotient_twist_comp_of_equiv {G H V W U : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U] {Q : Representation ℂ H U}
    {σ₁ : Representation ℂ G V} {σ₂ : Representation ℂ G W} (e : σ₁.Equiv σ₂) (χ : G →* ℂˣ) (φ : H →* G)
    (h : IsSubquotient Q ((twist σ₁ χ).comp φ)) : IsSubquotient Q ((twist σ₂ χ).comp φ) := by sorry
