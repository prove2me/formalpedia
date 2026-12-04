-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PtExist.adAt_sig_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:24:36.637759+00:00
-- url     : https://prove2.me/submissions/52346c16-f019-42d4-a6cc-db3b18c52266

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Theorems.hex_d4.hex_25.Thm_GlobalTheory_Mem_Col2_PtExist_adAt_idem
import Theorems.hex_e2.hex_16.Thm_GlobalTheory_Mem_Col2_valued_sigR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PtExist
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
variable [StarRing E] (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
open Classical
namespace GlobalTheory.Mem.Col2.PtExist
theorem _root_.solution (P w : HeightOneSpectrum (𝓞 E)) : adAt F w (σ (idem F P)) = if conjPrime₂ w = P then 1 else 0 := by
  split_ifs with h
  · have e := valued_sigR hc w (idem F P - 1)
    rw [map_sub (adAt F (conjPrime₂ w)), adAt_idem, if_pos h, map_one, sub_self, map_zero, Valuation.zero_iff, map_sub,
      map_sub, map_one, map_one, sub_eq_zero] at e
    exact e
  · have e := valued_sigR hc w (idem F P)
    rwa [adAt_idem, if_neg h, map_zero, Valuation.zero_iff] at e
end GlobalTheory.Mem.Col2.PtExist
