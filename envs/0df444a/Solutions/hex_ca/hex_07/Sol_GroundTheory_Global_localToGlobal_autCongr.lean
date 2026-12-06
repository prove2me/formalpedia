-- Prove2me | solution 1 for GroundTheory.Global.localToGlobal_autCongr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:29:49.890271+00:00
-- url     : https://prove2.me/submissions/330dd0ec-e6f8-488e-b9e4-90bf92b24c4a

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Theorems.hex_dd.hex_bd.Thm_GroundTheory_Global_localToGlobal_decompositionMulEquiv
import Theorems.hex_93.hex_7f.Thm_GroundTheory_Global_decompositionMulEquiv_conj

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
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global
theorem _root_.solution (σ : Gal(L/K)) (w w' : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] [w'.asIdeal.LiesOver v.asIdeal] (h : w' = σ • w)
    (T : Gal(w.adicCompletion L/v.adicCompletion K)) :
    localToGlobal v w' ((SemiLocal.galEquiv v σ w w' h).autCongr T) =
      σ * localToGlobal v w T * σ⁻¹ := by
  obtain ⟨τ, rfl⟩ := (decompositionMulEquiv v w).surjective T
  have hτ : σ * τ * σ⁻¹ ∈ MulAction.stabilizer Gal(L/K) w'.asIdeal := by
    subst h
    rw [MulAction.mem_stabilizer_iff, SemiLocal.smul_asIdeal, mul_smul, mul_smul, inv_smul_smul,
      smul_asIdeal_of_mem_stabilizer w τ]
  rw [← decompositionMulEquiv_conj v σ w w' h τ hτ, localToGlobal_decompositionMulEquiv,
    localToGlobal_decompositionMulEquiv]
end GroundTheory.Global
