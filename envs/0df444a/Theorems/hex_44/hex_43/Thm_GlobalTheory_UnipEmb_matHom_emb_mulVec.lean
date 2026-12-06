-- Prove2me | Theorems.hex_44.hex_43.Thm_GlobalTheory_UnipEmb_matHom_emb_mulVec
-- name    : GlobalTheory.UnipEmb.matHom_emb_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:52.124663+00:00
-- url     : https://prove2.me/theorems/4443c67c-b182-5922-9895-3a26b222159f
-- title:
--   Unip Emb: mat Hom emb mul Vec
-- statement:
--   The Unip Emb construction uses the mat Hom emb mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasisLocalBlockForm.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasisLocalBlockForm.lean#L29-L32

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
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocAdMul
import Definitions.hex_d2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnipotentEmbeddingActionStatement
import Definitions.hex_03.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpanColumnInclusionStatement
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitProjectionColumnSpanMemStatement
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitProjectionOrthogonalColumnFixedStatement
import Definitions.hex_ff.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitUnitaryFixesOrthogonalComplementStatement
import Definitions.hex_de.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalConjugateDisplacementSpanStatement
import Definitions.hex_10.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleBlockPlacementIndexValueStatement
import Definitions.hex_44.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasisLocalBlockForm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.UnipEmb

theorem GlobalTheory.UnipEmb.matHom_emb_mulVec : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F)) (x : GLoc σ J v) (y : Fin n → AF F ⊗[F] E),
    (matHom (AF F) σ J (emb σ J v x)).1 *ᵥ y =
      y + fun k => GlobalTheory.UnipEmb.locInc F E v ((((matHom (Fv F v) σ J x).1 - 1) *ᵥ fun i => compFin F E v (y i)) k) := by sorry
