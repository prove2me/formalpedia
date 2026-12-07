-- Prove2me | Theorems.hex_23.hex_dd.Thm_CityGMW_gmw_complete
-- name    : CityGMW.gmw_complete
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:05.448124+00:00
-- url     : https://prove2.me/theorems/23dd9998-55e5-5ae9-a442-db53ace35ce1
-- title:
--   GMW 3-colouring: perfect completeness
-- statement:
--   Let $\varphi$ be a proper 3-colouring of a nonempty edge list $E$. Over a uniform colour permutation $\pi$, uniform commitment coins $r$ and a uniform challenge edge $e\in E$, the honest prover's opening is accepted with probability $1$.
-- source:
--   Goldreich, Micali, Wigderson, Proofs that yield nothing but their validity or all languages in NP have zero-knowledge proof systems, J. ACM 38(3), 1991, https://doi.org/10.1145/116825.116852, Section 4 (graph 3-colourability protocol)

import Definitions.hex_eb.hex_cd.Def_CityGMW

namespace CityGMW

/-- **Perfect completeness.** For a proper 3-colouring `φ` of a nonempty edge list, the
honest prover (uniform `π`, uniform coins `r`) is accepted on a uniform challenge edge with
probability `1`. -/
theorem gmw_complete {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (φ : V → Fin 3) (hφ : Proper E φ) (hE : E.Nonempty) :
    prob (fun w : Equiv.Perm (Fin 3) × (V → Cm.ρ) × Edge E =>
      Accepts Cm (honestCommit Cm φ w.1 w.2.1) w.2.2 (honestOpen Cm φ w.1 w.2.1 w.2.2)) = 1 := by
  sorry

end CityGMW
