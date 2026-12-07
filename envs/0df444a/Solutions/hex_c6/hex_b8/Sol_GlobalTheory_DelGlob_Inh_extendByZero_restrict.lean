-- Prove2me | solution 1 for GlobalTheory.DelGlob.Inh.extendByZero_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:46:37.620307+00:00
-- url     : https://prove2.me/submissions/418f61ed-ee20-4631-a94d-420f1747cc17

import Mathlib
import Definitions.hex_31.hex_c0.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_EpsilonConsistencyFiniteOrder
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLocExtProper
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_DelGlob_Inh_resG_injective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DelGlob
variable {Ω : Type} [Field Ω]
attribute [instance] GTerm.fld GTerm.nf GTerm.alg GTerm.cl GTerm.algK GTerm.tow
open GlobalTheory.DelGlob.Inh
variable {L : Type} [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω]
variable (k : Type) [Field k] [Algebra k Ω] [Algebra k L] [IsScalarTower k L Ω]
omit [NumberField L] [IsAlgClosure L Ω]
namespace GlobalTheory.DelGlob.Inh
theorem _root_.solution (χ : G L Ω →* ℂˣ) (τ : G L Ω) : ext0 k χ (resG k L Ω τ) = χ τ := by
  have hx : ∃ τ' : G L Ω, resG k L Ω τ' = resG k L Ω τ := ⟨τ, rfl⟩
  rw [ext0, dif_pos hx, resG_injective k hx.choose_spec]
end GlobalTheory.DelGlob.Inh
