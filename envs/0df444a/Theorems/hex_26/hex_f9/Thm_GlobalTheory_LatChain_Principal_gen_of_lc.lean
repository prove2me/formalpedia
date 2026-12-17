-- Prove2me | Theorems.hex_26.hex_f9.Thm_GlobalTheory_LatChain_Principal_gen_of_lc
-- name    : GlobalTheory.LatChain.Principal.gen_of_lc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:12:10.003621+00:00
-- url     : https://prove2.me/theorems/26f9aafb-9448-54ea-8eda-4fa7285a98ab
-- title:
--   Principal: gen of lc
-- statement:
--   The Principal construction uses the gen of lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverRegularisingFunctions.lean#L26-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverRegularisingFunctions.lean#L26-L40

import Mathlib
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriModOfBlockTriangular
import Definitions.hex_7c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlowupEffectiveCartierCoverStatement
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMorphismGenericPointSpecializesStatement
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIdealSheafAwayFromP
import Definitions.hex_e1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverRegularisingFunctions
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat GlobalTheory.LatChain Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.LatChain GlobalTheory.LatChain.Principal
variable {K K' : Type} [Field K] [Field K'] {R : Subring K} {R' : Subring K'} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem GlobalTheory.LatChain.Principal.gen_of_lc {f : σ → K} {g : τ → K} {η : K} (h : Gen R g η) (hf : ∀ s, Lc R g (f s))
    (hg : ∀ t, Lc R f (g t)) : Gen R f η := by sorry
