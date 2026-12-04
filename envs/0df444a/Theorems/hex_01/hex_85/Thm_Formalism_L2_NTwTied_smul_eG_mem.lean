-- Prove2me | Theorems.hex_01.hex_85.Thm_Formalism_L2_NTwTied_smul_eG_mem
-- name    : Formalism.L2.NTwTied.smul_eG_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:59:26.555475+00:00
-- url     : https://prove2.me/theorems/01859c93-1c8f-58f6-b92c-5e87b7fbdc0d
-- title:
--   NTw Tied: smul e G mem
-- statement:
--   The NTw Tied construction uses the smul e G mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L233-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/WittCoreInclusionMulVecMemLatticeCompletionAtPla.lean#L233-L241

import Definitions.hex_57.hex_7a.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwDefs
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_52.hex_48.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedGal
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.TwC Polynomial
open scoped TensorProduct NNReal
open Formalism Formalism.L2

theorem Formalism.L2.NTwTied.smul_eG_mem {D : D7} {F : TwFrame D} (T : NTwTied D F) (i : D.ntw.Tw) (j : ℕ) (b : Bool)
    (c : D.ntw.O i) (f : D.nexp.Fm i j b) (hf : f ∈ NForms.Fm0 D i j b)
    (hB : c • NForms.eG D i j b f ∈ D.nexp.Bsup i j b) :
    c • NForms.eG D i j b f ∈ LinearMap.range (D.nexp.embB i j b) := by sorry
