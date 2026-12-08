-- Prove2me | Theorems.hex_41.hex_74.Thm_PositivityTheory_ThKG_Loc_Iwa_mem_lineStab
-- name    : PositivityTheory.ThKG.Loc.Iwa.mem_lineStab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:42:32.954436+00:00
-- url     : https://prove2.me/theorems/4174bd14-5f0e-588e-9fad-d5e0e700be2d
-- title:
--   Iwa: mem line Stab
-- statement:
--   The Iwa construction uses the mem line Stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/MemLineStab.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/MemLineStab.lean#L60-L68

import Definitions.hex_f2.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabiliserSplitPlace
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_b0.hex_8d.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_MemLineStab
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}

theorem PositivityTheory.ThKG.Loc.Iwa.mem_lineStab {x : Fin n → E} {g : GAd σ J} (β : GL (Fin 1) (AF F ⊗[F] E))
    (h : (matHom _ σ J g).1 * (Matrix.replicateCol (Fin 1) x).map (inclR (AF F)) =
      (Matrix.replicateCol (Fin 1) x).map (inclR (AF F)) * β.1) : g ∈ lineStab σ J x := by sorry
