-- Prove2me | Theorems.hex_30.hex_39.Thm_GlobalTheory_Ord2_FirstDer_isClosed_kerSub
-- name    : GlobalTheory.Ord2.FirstDer.isClosed_kerSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:41:14.079291+00:00
-- url     : https://prove2.me/theorems/30390cbd-b93c-5757-b97d-65a69cb044cf
-- title:
--   First Der: is Closed ker Sub
-- statement:
--   The First Der construction uses the is Closed ker Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnramifiedCocycleKillsRoots.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnramifiedCocycleKillsRoots.lean#L116-L128

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_7c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIneSmulIff
import Definitions.hex_5d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSmulLeSelf
import Definitions.hex_c5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedCocycleKillsRoots
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix Pointwise
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.FirstDer
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem GlobalTheory.Ord2.FirstDer.isClosed_kerSub [IsAlgClosure ℚ Ω] {W : R2 Ω l} {ψ : G ℚ Ω →* Multiplicative (ZMod (l ^ n))}
    {Y : G ℚ Ω → ZMod (l ^ n) → Fin 2 → Qbar l}
    (hY : ∀ s t x, Y (s * t) x = Y s x + mat W s *ᵥ Y t (x - (ψ s).toAdd))
    (hW : Continuous W) (hψ : IsOpen (ψ.ker : Set (G ℚ Ω))) (hYc : Continuous Y) :
    IsClosed (kerSub W ψ Y hY : Set (G ℚ Ω)) := by sorry
