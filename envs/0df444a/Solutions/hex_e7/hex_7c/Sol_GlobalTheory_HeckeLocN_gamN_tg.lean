-- Prove2me | solution 1 for GlobalTheory.HeckeLocN.gamN_tg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:12:56.829483+00:00
-- url     : https://prove2.me/submissions/00f107a9-4611-4912-87e9-ef2c95c453d2

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_dc.hex_e2.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdTie
import Definitions.hex_c9.hex_c5.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdStd
import Definitions.hex_ad.hex_34.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdProj
import Definitions.hex_72.hex_0c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeLift0
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC
noncomputable section
open GlobalTheory GlobalTheory.HeckeLocN
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}
namespace GlobalTheory.HeckeLocN
theorem _root_.solution (D : D7) (hD : PlGwDisj D) (k : Fin 2) (v : D.nd.PlG k) : gamN D (D.naut.plGw k v) = D.ntypes.tg k v := by
  classical
  have h : ∃ kv : (Σ k, D.nd.PlG k), D.naut.plGw kv.1 kv.2 = D.naut.plGw k v := ⟨⟨k, v⟩, rfl⟩
  unfold gamN
  rw [dif_pos h]
  have key : ∀ kv : (Σ k, D.nd.PlG k), D.naut.plGw kv.1 kv.2 = D.naut.plGw k v → kv = ⟨k, v⟩ := by
    rintro ⟨k', v'⟩ e
    obtain rfl := hD k' k v' v e
    obtain rfl := D.naut.plGw_inj k' e
    rfl
  rw [key _ h.choose_spec]
end GlobalTheory.HeckeLocN
