-- Prove2me | Theorems.hex_07.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_Br_lev_bad
-- name    : Formalism.L2.GlobalTheoryTheory.Br.lev_bad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:00:56.510881+00:00
-- url     : https://prove2.me/theorems/075ee988-43f6-5fe2-97c2-ef55188b8907
-- title:
--   Br: lev bad
-- statement:
--   The Br construction uses the lev bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/InJSymRestrict.lean#L109-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/InJSymRestrict.lean#L109-L149

import Definitions.hex_d1.hex_69.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_CTExtUnitary
import Definitions.hex_3e.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InJSymRestrict
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.Br.lev_bad (Tf : FormsTiedSym D u Ch chOf) (K : GL (Fin (D.R.N D.R.m - 1)) (D.host.E ⊗[D.host.F] (FiniteAdeleRing (𝓞 D.host.F) D.host.F)))
    (G : GL (Fin (D.R.N D.R.m)) (D.host.E ⊗[D.host.F] (FiniteAdeleRing (𝓞 D.host.F) D.host.F)))
    (hE : IsExt D Tf.til.z0 (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) K.1 G.1)
    (hG : G ∈ (Tf.cls D.R.m le_rfl (Or.inr rfl)).lev.U) (v : HeightOneSpectrum (𝓞 D.host.F))
    (hlev : bc (prV (E := D.host.E) v) K ∈ levelVL (sigD D) (gramP D) v Tf.clsP.lev.Lb)
    (i : Fin 2) (h : (D.host.g i : 𝓞 D.host.F) ∈ v.asIdeal) :
    bc (prV (E := D.host.E) v) K ∈ Tf.clsP.lev.Uloc v := by sorry
