-- Prove2me | solution 1 for GlobalTheory.JetPoint.coe_jetOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:32:31.311083+00:00
-- url     : https://prove2.me/submissions/3cbb55e7-9d6b-421e-a855-9e488f09ef37

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetPoint
variable {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetPoint
theorem _root_.solution (lam : ι → DomWeight a) (lam' : ι → DomWeight b) (J : (DVar ι a b →₀ ℕ) → K) (n : ι → ℕ)
    (F : VV K lam) (h : jetMap J n (F : Pol K ι a) ∈ VV K lam') :
    ((jetOp lam lam' J n F : VV K lam') : Pol K ι b) = jetMap J n (F : Pol K ι a) := by
  have h1 : retrVV K lam' ((⟨_, h⟩ : VV K lam') : Pol K ι b) = ⟨_, h⟩ := Submodule.projectionOnto_apply_left _ _
  exact congrArg Subtype.val h1
end GlobalTheory.JetPoint
