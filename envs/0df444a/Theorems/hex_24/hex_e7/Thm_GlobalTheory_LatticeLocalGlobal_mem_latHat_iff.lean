-- Prove2me | Theorems.hex_24.hex_e7.Thm_GlobalTheory_LatticeLocalGlobal_mem_latHat_iff
-- name    : GlobalTheory.LatticeLocalGlobal.mem_latHat_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:48:08.695884+00:00
-- url     : https://prove2.me/theorems/24e76eba-7cf5-5f18-bde2-ad2249f63e0c
-- title:
--   Lattice Local Global: mem lat Hat iff
-- statement:
--   The Lattice Local Global construction uses the mem lat Hat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemAdelicLatticeIffLocalSelfDualCompletion.lean#L65-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemAdelicLatticeIffLocalSelfDualCompletion.lean#L65-L110

import Mathlib
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_fa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ImportsBis
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatticeLocalGlobal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable [StarRing E]

theorem GlobalTheory.LatticeLocalGlobal.mem_latHat_iff :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
      (V : HSpace E) (y : Fin V.rank → Af F ⊗[F] E),
      y ∈ Formalism.MainNotions.StandardLattice.latHat F E {x : Fin V.rank → E | ∑ i, x i • V.frame i ∈ V.L0} ↔
        ∀ v : HeightOneSpectrum (𝓞 F),
          (fun i => Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v) (AlgHom.id F E) (y i)) ∈
            GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := F) V v := by sorry
