-- Prove2me | Theorems.hex_24.hex_0d.Thm_GlobalTheory_Ord2_vanish_NS
-- name    : GlobalTheory.Ord2.vanish_NS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:32:31.195315+00:00
-- url     : https://prove2.me/theorems/240d69f0-8b04-51ca-9fed-0894fcbb5c84
-- title:
--   Ord2: vanish NS
-- statement:
--   The Ord2 construction uses the vanish NS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductDualTwistIsTwoCocycleUnramified.lean#L84-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CupProductDualTwistIsTwoCocycleUnramified.lean#L84-L129

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalConditionsIndependentOfPlaceOver
import Definitions.hex_c4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductDualTwistIsTwoCocycleUnramified
import Theorems.hex_c1.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx5_Z1
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_83.hex_ae.Thm_GlobalTheory_ResRecip_vanish_NS
import Theorems.hex_9a.hex_72.Thm_GlobalTheory_SelInf_vanish_NS
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.vanish_NS [IsAlgClosure ℚ Ω] {S : Finset Pl} (hS : ContainsAbove S l) (V : R2 Ω l)
    (hV : Continuous fun s => mat V s) {z : G ℚ Ω → Fin 2 → Qbar l} (hz : z ∈ Z1 (Loc.colRep V))
    (hu : Unr V z) (hI : ∀ w, w ∉ S → ∀ B : ValuationSubring Ω, IsPlaceOver B w → Ine (F := ℚ) B ≤ V.ker) :
    ∀ α ∈ NS Ω (S : Set Pl), mat V α = 1 ∧ z α = 0 := by sorry
