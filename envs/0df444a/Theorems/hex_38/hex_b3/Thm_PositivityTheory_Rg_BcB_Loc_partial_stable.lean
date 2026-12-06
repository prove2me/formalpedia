-- Prove2me | Theorems.hex_38.hex_b3.Thm_PositivityTheory_Rg_BcB_Loc_partial_stable
-- name    : PositivityTheory.Rg.BcB.Loc.partial_stable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T17:48:34.899721+00:00
-- url     : https://prove2.me/theorems/38b32103-ce9e-53ed-85d1-ff9bc77061be
-- title:
--   Loc: partial stable
-- statement:
--   The Loc construction uses the partial stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/FixedVectorVanishing/FixedEqZeroOfMemISup.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/FixedVectorVanishing/FixedEqZeroOfMemISup.lean#L20-L28

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_27.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_FixedVectorVanishing_FixedEqZeroOfMemISup
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Loc
variable {G X V : Type} [Group G] [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.Rg.BcB.Loc.partial_stable (ρ : Representation ℂ G V) (σ : Representation ℂ G X) {ι : Type}
    (f : ι → X →ₗ[ℂ] V) (hf : ∀ i g x, f i (σ g x) = ρ g (f i x)) (s : Finset ι) (g : G) :
    ∀ y ∈ ⨆ i ∈ s, LinearMap.range (f i), ρ g y ∈ ⨆ i ∈ s, LinearMap.range (f i) := by sorry
