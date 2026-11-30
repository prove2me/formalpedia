-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.par_parG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:16:41.657993+00:00
-- url     : https://prove2.me/submissions/c7d0cd39-cae4-4999-8e38-d2a98418af64

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_7f.hex_73.Thm_GlobalTheory_Shin_HcAssoc_inPar_eq
import Theorems.hex_82.hex_0a.Thm_GlobalTheory_Shin_HcAssoc_coe_tlG
import Theorems.hex_70.hex_73.Thm_GlobalTheory_Shin_HcAssoc_coe_brG
import Theorems.hex_d1.hex_a6.Thm_GlobalTheory_Shin_HcAssoc_par_par

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcAssoc
theorem _root_.solution {a b c n : ℕ} (hn : n = a + b + c) (z : GL (Fin n) F) :
    (InPar (a + b) z ∧ InPar a (tlG (a + b) z)) ↔ (InPar a z ∧ InPar b (brG a (b + c) z)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [inPar_eq, coe_tlG hn z h1] at h2
    obtain ⟨h3, h4⟩ := (par_par hn (z : Matrix (Fin n) (Fin n) F)).1 ⟨h1, h2⟩
    refine ⟨h3, ?_⟩
    rw [inPar_eq, coe_brG (by omega : n = a + (b + c)) z h3]
    exact h4
  · rintro ⟨h3, h4⟩
    rw [inPar_eq, coe_brG (by omega : n = a + (b + c)) z h3] at h4
    obtain ⟨h1, h2⟩ := (par_par hn (z : Matrix (Fin n) (Fin n) F)).2 ⟨h3, h4⟩
    refine ⟨h1, ?_⟩
    rw [inPar_eq, coe_tlG hn z h1]
    exact h2
end GlobalTheory.Shin.HcAssoc
