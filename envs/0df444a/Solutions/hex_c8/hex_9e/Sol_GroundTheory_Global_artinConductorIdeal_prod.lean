-- Prove2me | solution 1 for GroundTheory.Global.artinConductorIdeal_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:43:33.527768+00:00
-- url     : https://prove2.me/submissions/c05b95a2-dc0c-497c-8ee3-bbf9d3a8887a

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Theorems.hex_39.hex_dd.Thm_GroundTheory_Global_artinExponent_prod
import Theorems.hex_42.hex_92.Thm_GroundTheory_Global_hasFiniteMulSupport_artinExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
namespace GroundTheory.Global
theorem _root_.solution (ρ : Representation ℂ Gal(L/K) V)
    (ρ' : Representation ℂ Gal(L/K) W) :
    artinConductorIdeal (ρ.prod ρ') = artinConductorIdeal ρ * artinConductorIdeal ρ' := by
  rw [artinConductorIdeal, artinConductorIdeal, artinConductorIdeal,
    ← finprod_mul_distrib (hasFiniteMulSupport_artinExponent ρ)
      (hasFiniteMulSupport_artinExponent ρ')]
  exact finprod_congr fun v ↦ by rw [artinExponent_prod, pow_add]
end GroundTheory.Global
