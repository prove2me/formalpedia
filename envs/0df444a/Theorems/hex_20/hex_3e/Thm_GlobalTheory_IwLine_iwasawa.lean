-- Prove2me | Theorems.hex_20.hex_3e.Thm_GlobalTheory_IwLine_iwasawa
-- name    : GlobalTheory.IwLine.iwasawa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:59:21.545911+00:00
-- url     : https://prove2.me/theorems/203e0c1f-b974-546a-a847-66881ead84cd
-- title:
--   Iw Line: iwasawa
-- statement:
--   The Iw Line construction uses the iwasawa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfSig.lean#L101-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfSig.lean#L101-L169

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairLatticeLocalSplitStatement
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorLatticeLocalStatement
import Definitions.hex_47.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIwasawaMajorantFrameStatement
import Definitions.hex_89.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicArchimedeanEigenvectorStatement
import Definitions.hex_c6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLineStatement
import Definitions.hex_17.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantFrameCommutesCartanStatement
import Definitions.hex_d8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhereStatement
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Theorems.hex_8d.hex_55.Thm_Formalism_L2_Pj_iwasawa
import Theorems.hex_70.hex_1c.Thm_GlobalTheory_RealIwasawa_iwasawa
import Theorems.hex_cc.hex_9f.Thm_GlobalTheory_ValIwasawa_iwasawa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwLine
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.AdelicU
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.IwLine.iwasawa (B : Base F E) {n n₁ : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {r s : ℕ} {H : Plane E n n₁} {i₀ i₁ : ℕ}
    (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hH : H.IsAdapted σ B X X₁ i₀ i₁) (g : UA σ X.J) :
    ∃ p ∈ lineStab σ X.J H.x, ∃ k ∈ GlobalTheory.StabHaar.stabK (σ := σ) B X, g = p * k := by sorry
