-- Prove2me | Theorems.hex_3b.hex_60.Thm_GlobalTheory_TamOne_coe_latLoc_eq_locLattice
-- name    : GlobalTheory.TamOne.coe_latLoc_eq_locLattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:05:16.238386+00:00
-- url     : https://prove2.me/theorems/3b60a585-ce47-5d4b-aaa0-748b5a2480af
-- title:
--   Tam One: coe lat Loc eq loc Lattice
-- statement:
--   The Tam One construction uses the coe lat Loc eq loc Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitaryConjugateTranspose.lean#L47-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitaryConjugateTranspose.lean#L47-L85

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_38.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.TamOne.coe_latLoc_eq_locLattice (Λ : Submodule (𝓞 E) (Fin r → E))
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    ((latLoc (maximalRealSubfield E) Λ v : Submodule _ _) :
        Set (Fin r → Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) =
      (GlobalTheory.SelfDualGenus.locLattice v Λ : Set (Fin r → GlobalTheory.SelfDualGenus.LocAlg v)) := by sorry
