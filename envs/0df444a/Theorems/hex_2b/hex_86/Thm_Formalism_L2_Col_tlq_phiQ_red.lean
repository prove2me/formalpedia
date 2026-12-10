-- Prove2me | Theorems.hex_2b.hex_86.Thm_Formalism_L2_Col_tlq_phiQ_red
-- name    : Formalism.L2.Col.tlq_phiQ_red
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T08:20:06.906972+00:00
-- url     : https://prove2.me/theorems/2b86ff6d-4944-5aed-8718-ec1bdaed3e9f
-- title:
--   Col: tlq phi Q red
-- statement:
--   The Col construction uses the tlq phi Q red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L624-L645
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTopLawTw.lean#L624-L645

import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.tlq_phiQ_red (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    {k₀ r c' n' n : ℕ} (hc' : c' = 0) (hn' : r ≤ n') (hn : r ≤ n) (x x' : HomE E n' (n + 0))
    (hx : ∀ s l, IntAt P (x (Pi.single s 1) l)) (hx' : ∀ s l, IntAt P (x' (Pi.single s 1) l)) (hred : redMQ P x = redMQ P x') :
    LocE.PhiQ q ξ k₀ r c' n' 0 n (x ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) =
      LocE.PhiQ q ξ k₀ r c' n' 0 n (x' ∘ₗ LinearMap.funLeft E E (Fin.castAdd c')) := by sorry
