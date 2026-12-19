-- Prove2me | Theorems.hex_34.hex_1b.Thm_GlobalTheory_KZ_UnitPres_layer_one
-- name    : GlobalTheory.KZ.UnitPres.layer_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T18:29:28.092498+00:00
-- url     : https://prove2.me/theorems/341beea7-be0e-586c-a16c-498b369e4797
-- title:
--   Unit Pres: layer one
-- statement:
--   The Unit Pres construction uses the layer one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHtPresNu7.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHtPresNu7.lean#L58-L63

import Mathlib
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTPresNuOfPolys
import Definitions.hex_bf.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IwSys2
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_b0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegral
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerElementFixedFieldClosedSubgroup
import Definitions.hex_b1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPolynomialPrimitiveRootOfCyclotomicInertia
import Definitions.hex_0d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsClosedInertiaCyclotomicKernel
import Definitions.hex_59.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPrimitiveRootSubOnePowTotient
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyProdInv
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHtPresNu7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ
open scoped Matrix
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.UnitPres
open GlobalTheory.KumUnit
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KZ.UnitPres.layer_one {c : Coef l} {A : ValuationSubring Ω} {ν : G ℚ Ω → (Qbar l)ˣ} {r : ℕ}
    {z : G ℚ Ω → (ZMod (l ^ r))ˣ → Qbar l} (hz : Layer2 c A ν r z) : z 1 1 = 0 := by sorry
