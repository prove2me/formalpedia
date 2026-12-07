-- Prove2me | Theorems.hex_27.hex_7c.Thm_GlobalTheory_LeviConjHaar_conj_mem_unip
-- name    : GlobalTheory.LeviConjHaar.conj_mem_unip
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:31.107139+00:00
-- url     : https://prove2.me/theorems/277cf9e0-37bc-518d-acc6-bf734d1a4db9
-- title:
--   Levi Conj Haar: conj mem unip
-- statement:
--   The Levi Conj Haar construction uses the conj mem unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviUnipotentMeasureFormula.lean#L22-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviUnipotentMeasureFormula.lean#L22-L45

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_35.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnip
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_c1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExistsStatement
import Definitions.hex_cf.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryLeviLiftStatement
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingInjectiveStatement
import Definitions.hex_6b.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentMeasureFormula
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviConjHaar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.LeviConjHaar.conj_mem_unip {d d₁ : ℕ} {W : Spc F E d} {H : Plane E d d₁} {k : UA σ W.J}
    {M : Matrix (Fin d₁) (Fin d₁) (AE F E)} (hx : mat k *ᵥ incV F H.x = incV F H.x)
    (hι : mat k * incM F H.ι = incM F H.ι * M) {u : UA σ W.J} (hu : u ∈ unip σ W H) :
    k⁻¹ * u * k ∈ unip σ W H := by sorry
