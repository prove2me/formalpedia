-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.RowTie.ufGL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:08:29.483248+00:00
-- url     : https://prove2.me/submissions/b0de695d-052c-4990-9e26-96b8f66163f3

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Theorems.hex_f3.hex_99.Thm_GlobalTheory_Mem_Col2_RowTie_ufGL_ratHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.RowTie
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.UG
open scoped TensorProduct
variable {X : Fields} (hc : CMData X.F X.E) {n : ℕ} [NeZero n] {SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q) (pref : DecoF X.E n ∅ SG Q → Prop) (σ : X.K →+* ℂ)
local notation "ιA" => inclE (F := X.F) (FiniteAdeleRing (𝓞 X.F) X.F)
omit [NeZero n]
namespace GlobalTheory.Mem.Col2.RowTie
theorem _root_.solution (g : UF X.E n) : ufGL X.E n g ∈ URat hc n := by
  obtain ⟨γ, rfl⟩ := (ratHom_bijective hc n).2 g
  rw [ufGL_ratHom]
  exact γ.2
end GlobalTheory.Mem.Col2.RowTie
