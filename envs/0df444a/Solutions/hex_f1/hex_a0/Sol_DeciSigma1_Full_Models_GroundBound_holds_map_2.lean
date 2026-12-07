-- Prove2me | solution 2 for DeciSigma1.Full.Models.GroundBound.holds_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:12:33.733925+00:00
-- url     : https://prove2.me/submissions/cb7b25a2-fc04-4082-a046-06511070e89f

module
public import Definitions.hex_e1.hex_20.Def_LeanPool_DeciSigma1_Semantics_PrefixSet
public import Definitions.hex_f0.hex_65.Def_LeanPool_DeciSigma1_Constraints_Basic
public import Definitions.hex_45.hex_df.Def_LeanPool_DeciSigma1_Semantics_Classes
public import Definitions.hex_54.hex_76.Def_LeanPool_DeciSigma1_Full_Models_Observations
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Full DeciSigma1.Full.Models
open DeciSigma1.Semantics
variable {n : ℕ}
theorem solution {V W : Type*} (f : V → W)
    (b : GroundBound n V) (ρ : W → Semantics.Tree n) :
    (b.map f).Holds ρ ↔ b.Holds (ρ ∘ f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
