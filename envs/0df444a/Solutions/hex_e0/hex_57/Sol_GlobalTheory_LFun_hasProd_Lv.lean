-- Prove2me | solution 1 for GlobalTheory.LFun.hasProd_Lv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:17:47.198048+00:00
-- url     : https://prove2.me/submissions/cdf08d54-7e17-4465-8f58-f4ebe5f43662

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Theorems.hex_96.hex_e2.Thm_GlobalTheory_LFun_Converges_hasProd
import Theorems.hex_41.hex_9e.Thm_GlobalTheory_LFun_mem_aboveF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LFun
theorem _root_.solution {S : Set (HeightOneSpectrum (𝓞 F))} {c : Fam E} {s : ℂ} (h : Converges (above E S) c s) :
    HasProd (fun v : {v // v ∉ S} => Lv c v.1 s) (LS S c s) := by
  let f : {w // w ∉ above E S} → {v // v ∉ S} := fun w => ⟨w.1.under (𝓞 F), w.2⟩
  have h1 := (Equiv.sigmaFiberEquiv f).hasProd_iff.2 h.hasProd
  refine h1.sigma fun v => ?_
  let e : {w // w ∈ aboveF (L := E) F v.1} ≃ {w // f w = v} :=
    { toFun := fun w => ⟨⟨w.1, fun hw : w.1.under (𝓞 F) ∈ S => v.2 (mem_aboveF.1 w.2 ▸ hw)⟩,
        Subtype.ext (mem_aboveF.1 w.2)⟩
      invFun := fun w => ⟨w.1.1, mem_aboveF.2 (congrArg Subtype.val w.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.hasProd_iff.1 (Finset.hasProd (aboveF (L := E) F v.1) fun w => locL c w s)
end GlobalTheory.LFun
