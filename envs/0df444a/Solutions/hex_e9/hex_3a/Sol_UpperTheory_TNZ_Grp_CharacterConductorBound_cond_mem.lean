-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.CharacterConductorBound.cond_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T10:24:17.151725+00:00
-- url     : https://prove2.me/submissions/c5589b43-7aa4-46a3-9d3a-20ebcb9488ae

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_9f.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_CharacterConductorBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.CharacterConductorBound
namespace UpperTheory.TNZ.Grp.CharacterConductorBound
theorem _root_.solution (ψ : 𝒪[k]ˣ →* ℂˣ) (h : (Lv ψ).Nonempty) : cond ψ ∈ Lv ψ := Nat.sInf_mem h
end UpperTheory.TNZ.Grp.CharacterConductorBound
