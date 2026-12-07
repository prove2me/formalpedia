-- Prove2me | solution 1 for GroundTheory.Global.Modulus.unitFiltrationUnits_le_ker_localSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:50:21.902139+00:00
-- url     : https://prove2.me/submissions/13da8c5c-1cd1-4457-89f1-50cdc520300d

import Mathlib
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Theorems.hex_68.hex_6d.Thm_GroundTheory_Global_Modulus_finiteEmbedding_mem_congruenceSubgroup
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
import Theorems.hex_26.hex_27.Thm_GroundTheory_Global_mem_unitFiltrationUnits_zero_iff_valued
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_finiteEmbedding



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal WithZero
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped Pointwise
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)
variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
namespace GroundTheory.Global.Modulus
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.ideal) :
    LocalField.unitFiltrationUnits (v.adicCompletion K) 0 ≤ (localSymbol (𝔪.rayClassField Ω) v).ker := by
  intro u hu
  have hx : IdeleClassGroup.mk K (finiteEmbedding v u) ∈
      (ideleClassNorm K (𝔪.rayClassField Ω)).range := by
    rw [𝔪.range_ideleClassNorm_rayClassField Ω]
    exact ⟨_, 𝔪.finiteEmbedding_mem_congruenceSubgroup hv
      (mem_unitFiltrationUnits_zero_iff_valued.1 hu), rfl⟩
  rw [← ker_reciprocityMap, MonoidHom.mem_ker, reciprocityMap_mk, ideleSymbol_finiteEmbedding] at hx
  exact hx
end GroundTheory.Global.Modulus
