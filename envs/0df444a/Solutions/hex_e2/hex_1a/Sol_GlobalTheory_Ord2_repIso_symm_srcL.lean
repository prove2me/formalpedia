-- Prove2me | solution 1 for GlobalTheory.Ord2.repIso_symm_srcL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T06:54:27.697237+00:00
-- url     : https://prove2.me/submissions/34efa3a1-379a-44b9-afb4-f9fe935aed54

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_VanishOrdL
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_d3.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoConj
import Definitions.hex_c3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocPublishedOfLitCoh
import Definitions.hex_aa.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrdinaryNormalFormUnramifiedSourceStatement
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VanishOrdLOfZetaUr
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open GlobalTheory GlobalTheory.Ord2
namespace GlobalTheory.Ord2
theorem _root_.solution {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W W' : R2 Ω l}
    (h : RepIso W W') : RepIso W' W := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, fun s => ?_⟩
  rw [hg s]
  group
end GlobalTheory.Ord2
