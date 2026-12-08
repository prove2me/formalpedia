-- Prove2me | Theorems.hex_29.hex_fb.Thm_GlobalTheory_PlaneLeviUnit_dg_unitary
-- name    : GlobalTheory.PlaneLeviUnit.dg_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:37:53.759485+00:00
-- url     : https://prove2.me/theorems/29fbbbb3-e089-5454-a21a-7ffa36b3d962
-- title:
--   Plane Levi Unit: dg unitary
-- statement:
--   The Plane Levi Unit construction uses the dg unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLeviDecompositionExists.lean#L93-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLeviDecompositionExists.lean#L93-L110

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_f1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLeviDecompositionExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLeviUnit
open GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {d d₁ : ℕ}
variable {hd : d = d₁ + 2} {H' : Plane E d d₁}

theorem GlobalTheory.PlaneLeviUnit.dg_unitary (σ : E →ₐ[F] E) (J₁ : Matrix (Fin d₁) (Fin d₁) E) (a b : AE F E)
    (g : Matrix (Fin d₁) (Fin d₁) (AE F E)) (hg : gᵀ * incM F J₁ * g.map (cA σ) = incM F J₁)
    (hab : a * cA σ b = 1) (hba : b * cA σ a = 1) :
    (dg a b g)ᵀ * incM F (Matrix.fromBlocks J₁ 0 0 hyp) * (dg a b g).map (cA σ) =
      incM F (Matrix.fromBlocks J₁ 0 0 hyp) := by sorry
