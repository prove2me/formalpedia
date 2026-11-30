-- Prove2me | solution 1 for GroundTheory.PAdicHodge.grMap_tBdR_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:45:09.571145+00:00
-- url     : https://prove2.me/submissions/819742e3-6385-4aea-bb15-12e04a801af8

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Theorems.hex_e5.hex_3d.Thm_GroundTheory_PAdicHodge_mem_fil_iff_tBdR
import Theorems.hex_5c.hex_03.Thm_GroundTheory_PAdicHodge_thetaBDeRhamPlusField_cycloUnitBdR_zpow
import Theorems.hex_b1.hex_7f.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_tBdR_zpow
import Theorems.hex_d1.hex_7d.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_grMap_mk
import Theorems.hex_eb.hex_22.Thm_GroundTheory_PAdicHodge_cpTwistRep_apply
import Theorems.hex_e5.hex_af.Thm_GroundTheory_PAdicHodge_gal_smul_algebraMap_bDeRham
import Theorems.hex_e7.hex_ce.Thm_GroundTheory_PAdicHodge_gal_smul_mem_fil
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR
import Theorems.hex_27.hex_d4.Thm_GroundTheory_PAdicHodge_thetaBDeRhamPlusField_gal_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/L)) {i : ℤ}
    (x : IsPerfectoidField.fil ℂ_[p] p i) :
    IsPerfectoidField.grMap maximalIdeal_eq_span_tBdR i
        ⟨σ • (x : 𝔹dR), gal_smul_mem_fil σ x.2⟩ =
      cpTwistRep L i σ (IsPerfectoidField.grMap maximalIdeal_eq_span_tBdR i x) := by
  obtain ⟨b, hb⟩ := mem_fil_iff_tBdR.1 x.2
  have hσx : σ • (x : 𝔹dR) = algebraMap 𝔹 𝔹dR (tBdR p) ^ i *
      algebraMap 𝔹 𝔹dR ((cycloUnitBdR σ ^ i : 𝔹ˣ) * (σ • b)) := by
    rw [hb, smul_mul', gal_smul_algebraMap_tBdR_zpow, gal_smul_algebraMap_bDeRham, map_mul]
    ring
  have hmem : algebraMap 𝔹 𝔹dR (tBdR p) ^ i *
      algebraMap 𝔹 𝔹dR ((cycloUnitBdR σ ^ i : 𝔹ˣ) * (σ • b)) ∈ IsPerfectoidField.fil ℂ_[p] p i :=
    hσx ▸ gal_smul_mem_fil σ x.2
  have hmemx : algebraMap 𝔹 𝔹dR (tBdR p) ^ i * algebraMap 𝔹 𝔹dR b ∈
      IsPerfectoidField.fil ℂ_[p] p i := hb ▸ x.2
  have e1 : (⟨σ • (x : 𝔹dR), gal_smul_mem_fil σ x.2⟩ : IsPerfectoidField.fil ℂ_[p] p i) =
      ⟨_, hmem⟩ := Subtype.ext hσx
  have e2 : x = ⟨_, hmemx⟩ := Subtype.ext hb
  rw [e1, IsPerfectoidField.grMap_mk, e2, IsPerfectoidField.grMap_mk, map_mul,
    thetaBDeRhamPlusField_cycloUnitBdR_zpow, thetaBDeRhamPlusField_gal_smul, cpTwistRep_apply]
end GroundTheory.PAdicHodge
